-- Luau Bytecode Decompiler + Delta Save System (Robust Executor Compatible)

local OPS = {}
for name in ([[NOP BREAK LOADNIL LOADB LOADN LOADK MOVE GETGLOBAL SETGLOBAL GETUPVAL
SETUPVAL CLOSEUPVALS GETIMPORT GETTABLE SETTABLE GETTABLEKS SETTABLEKS GETTABLEN
SETTABLEN NEWCLOSURE NAMECALL CALL RETURN JUMP JUMPBACK JUMPIF JUMPIFNOT JUMPIFEQ
JUMPIFLE JUMPIFLT JUMPIFNOTEQ JUMPIFNOTLE JUMPIFNOTLT ADD SUB MUL DIV MOD POW ADDK
SUBK MULK DIVK MODK POWK AND OR ANDK ORK CONCAT NOT MINUS LENGTH NEWTABLE DUPTABLE
SETLIST FORNPREP FORNLOOP FORGLOOP FORGPREP_INEXT FASTCALL3 FORGPREP_NEXT NATIVECALL
GETVARARGS DUPCLOSURE PREPVARARGS LOADKX JUMPX FASTCALL COVERAGE CAPTURE SUBRK DIVRK
FASTCALL1 FASTCALL2 FASTCALL2K FASTCALL3 FORGPREP JUMPXEQKNIL JUMPXEQKB JUMPXEQKN
JUMPXEQKS IDIV IDIVK]]):gmatch("%S+") do OPS[#OPS + 1] = name end

local function set(text)
 local t = {}
 for w in text:gmatch("%S+") do t[w] = true end
 return t
end
local HAS_AUX = set([[GETGLOBAL SETGLOBAL GETIMPORT GETTABLEKS SETTABLEKS NAMECALL
JUMPIFEQ JUMPIFLE JUMPIFLT JUMPIFNOTEQ JUMPIFNOTLE JUMPIFNOTLT NEWTABLE SETLIST
FORGLOOP LOADKX FASTCALL2 FASTCALL2K FASTCALL3 JUMPXEQKNIL JUMPXEQKB JUMPXEQKN
JUMPXEQKS]])
local KEYWORDS = set([[and break do else elseif end false for function if in local nil
not or repeat return then true until while]])
local BINARY = { ADD = "+", SUB = "-", MUL = "*", DIV = "/", MOD = "%", POW = "^",
 IDIV = "//", AND = "and", OR = "or" }
local SKIP = set("NOP PREPVARARGS COVERAGE FASTCALL FASTCALL1 FASTCALL2 FASTCALL2K FASTCALL3")

---------------------------------------------------------------- parsing
local function parse(data)
 local pos = 1
 local function take(n)
 assert(pos + n - 1 <= #data, "unexpected end of bytecode")
 local s = data:sub(pos, pos + n - 1)
 pos = pos + n
 return s
 end
 local function byte() return take(1):byte() end
 local function u32() return (string.unpack("<I4", take(4))) end
 local function varint()
 local result, shift = 0, 0
 while true do
 local b = byte()
 result = result + (b % 128) * 2 ^ shift
 shift = shift + 7
 if b < 128 then return result end
 end
 end

 local version = byte()
 assert(version ~= 0, "compile error: " .. data:sub(2))
 assert(version >= 3 and version <= 6, "unsupported bytecode version " .. version)
 local typesVersion = version >= 4 and byte() or 0

 local strings = {}
 for i = 1, varint() do strings[i] = take(varint()) end
 if typesVersion == 3 then
 while byte() ~= 0 do varint() end
 end

 local protos = {}
 for i = 1, varint() do
 local p = { stack = byte(), params = byte(), upvalues = byte(), vararg = byte() ~= 0,
 code = {}, k = {} }
 if version >= 4 then
 byte()
 take(varint())
 end
 for c = 0, varint() - 1 do p.code[c] = u32() end

 for n = 0, varint() - 1 do
 local tag, c = byte(), { kind = "other" }
 if tag == 0 then c = { kind = "value" }
 elseif tag == 1 then c = { kind = "value", value = byte() ~= 0 }
 elseif tag == 2 then c = { kind = "value", value = (string.unpack("<d", take(8))) }
 elseif tag == 3 then c = { kind = "value", value = strings[varint()] }
 elseif tag == 4 then
 local id, names = u32(), {}
 for j = 1, bit32.rshift(id, 30) do
 names[j] = p.k[bit32.extract(id, 30 - 10 * j, 10)].value
 end
 c = { kind = "import", names = names }
 elseif tag == 5 then
 for _ = 1, varint() do varint() end
 c = { kind = "table", fields = {} }
 elseif tag == 6 then c = { kind = "closure", id = varint() + 1 }
 elseif tag == 7 then
 local x, y, z = string.unpack("<fff", take(16))
 c = { kind = "vector", x = x, y = y, z = z }
 elseif tag == 8 then
 c = { kind = "table", fields = {} }
 for _ = 1, varint() do
 local key, value = varint(), (string.unpack("<i4", take(4)))
 if value >= 0 then c.fields[#c.fields + 1] = { key, value } end
 end
 elseif tag == 9 then
 local negative, v = byte(), varint()
 c = { kind = "value", value = negative ~= 0 and -v or v }
 else error("unknown constant tag " .. tag) end
 p.k[n] = c
 end

 p.children = {}
 for n = 0, varint() - 1 do p.children[n] = varint() + 1 end
 varint() -- line defined
 varint() -- debug name
 local count = #p.code + 1
 if byte() ~= 0 then -- line info
 local gap = byte()
 take(count)
 take(4 * (bit32.rshift(count - 1, gap) + 1))
 end
 if byte() ~= 0 then -- debug info
 for _ = 1, varint() do varint(); varint(); varint(); byte() end
 for _ = 1, varint() do varint() end
 end
 protos[i] = p
 end
 return protos, varint() + 1
end

---------------------------------------------------------------- source output
local function literal(v)
 if type(v) == "string" then return (string.format("%q", v):gsub("\\\n", "\\n")) end
 if type(v) == "number" then
 if v ~= v then return "(0/0)" end
 if v == math.huge then return "math.huge" end
 if v == -math.huge then return "-math.huge" end
 if v == math.floor(v) and math.abs(v) < 2 ^ 53 then return string.format("%.0f", v) end
 return string.format("%.17g", v)
 end
 return tostring(v)
end

local function isName(s)
 return type(s) == "string" and s:match("^[%a_][%w_]*$") ~= nil and not KEYWORDS[s]
end

local function index(obj, key)
 if isName(key) then return obj .. "." .. key end
 return obj .. "[" .. literal(key) .. "]"
end

local CONDITIONAL = set([[JUMPIF JUMPIFNOT JUMPIFEQ JUMPIFLE JUMPIFLT JUMPIFNOTEQ
JUMPIFNOTLE JUMPIFNOTLT JUMPXEQKNIL JUMPXEQKB JUMPXEQKN JUMPXEQKS]])
local COMPARE = { EQ = "==", LE = "<=", LT = "<" }

local function decompile(protos, id, upnames, depth)
 local p = protos[id]
 local open, complete, methods = nil, true, {}
 local out, indent = {}, 0
 local function emit(s) out[#out + 1] = string.rep(" ", indent) .. s end
 local function fail(s) complete = false; emit("-- unsupported: " .. s) end
 local prefix = depth == 0 and "" or ("_" .. depth)
 local generation, extra = {}, {}
 local function reg(n)
 local name = (n < p.params and "p" or "v") .. n .. prefix
 if generation[n] then name = name .. "_g" .. generation[n] end
 return name
 end
 local function up(n) return upnames[n] or ("upvalue" .. n) end

 local function const(n)
 local c = p.k[n]
 if c.kind == "value" then return literal(c.value) end
 if c.kind == "vector" then
 return "Vector3.new(" .. literal(c.x) .. ", " .. literal(c.y) .. ", " .. literal(c.z) .. ")"
 end
 if c.kind == "table" then
 local t = {}
 for _, f in ipairs(c.fields) do t[#t + 1] = "[" .. const(f[1]) .. "] = " .. const(f[2]) end
 return "{" .. table.concat(t, ", ") .. "}"
 end
 complete = false
 return "nil --[[unsupported constant]]"
 end
 local function list(first, last)
 local t = {}
 for r = first, last do t[#t + 1] = reg(r) end
 return t
 end
 local function toTop(first)
 assert(open, "open value list without a source")
 local t = list(first, open.reg - 1)
 t[#t + 1] = open.expr
 open = nil
 return table.concat(t, ", ")
 end

 local code, size, loops = {}, 0, {}
 while p.code[size] do
 local w, pc = p.code[size], size
 local op = OPS[bit32.band(w, 255) + 1] or "UNKNOWN"
 local i = { op = op, a = bit32.extract(w, 8, 8), b = bit32.extract(w, 16, 8),
 c = bit32.rshift(w, 24), d = bit32.rshift(w, 16), len = HAS_AUX[op] and 2 or 1 }
 if i.d >= 32768 then i.d = i.d - 65536 end
 if i.len == 2 then i.aux = p.code[pc + 1] end
 if CONDITIONAL[op] or op == "JUMP" or op == "JUMPBACK" or op:match("^FOR.*PREP") then
 i.target = pc + 1 + i.d
 elseif op == "JUMPX" then
 local e = bit32.rshift(w, 8)
 i.target = pc + 1 + (e >= 8388608 and e - 16777216 or e)
 end
 if i.target and i.target <= pc and not op:match("^FOR") then
 loops[i.target] = math.max(loops[i.target] or 0, pc)
 end
 code[pc] = i
 size = size + i.len
 end

 local function condition(i)
 local a = reg(i.a)
 if i.op == "JUMPIF" then return a, "not " .. a end
 if i.op == "JUMPIFNOT" then return "not " .. a, a end
 local kind = i.op:match("^JUMPXEQK(%u+)$") or i.op:match("^JUMPXEQK(%u)$")
 if kind then
 local value = "nil"
 if kind == "B" then value = tostring(bit32.band(i.aux, 1) == 1)
 elseif kind ~= "NIL" then value = const(bit32.band(i.aux, 0xFFFFFF)) end
 local eq, ne = a .. " == " .. value, a .. " ~= " .. value
 if bit32.rshift(i.aux, 31) == 1 then return ne, eq end
 return eq, ne
 end
 local negated, cmp = i.op:match("^JUMPIF(N?O?T?)(%u%u)$")
 local yes = a .. " " .. COMPARE[cmp] .. " " .. reg(i.aux)
 local no = cmp == "EQ" and (a .. " ~= " .. reg(i.aux)) or ("not (" .. yes .. ")")
 if negated == "NOT" then return no, yes end
 return yes, no
 end

 local function closure(i)
 local child = i.op == "NEWCLOSURE" and p.children[i.d] or p.k[i.d].id
 local proto, names, copies, values = protos[child], {}, {}, {}
 local pc = i.pc + 1
 for n = 0, proto.upvalues - 1 do
 local cap = code[pc]
 assert(cap and cap.op == "CAPTURE", "missing CAPTURE")
 if cap.a == 2 then names[n] = up(cap.b)
 elseif cap.a == 1 or cap.b == i.a then names[n] = reg(cap.b)
 else 
 names[n] = "c" .. n .. "_" .. (depth + 1)
 copies[#copies + 1], values[#values + 1] = names[n], reg(cap.b)
 end
 pc = pc + 1
 end
 local params = {}
 for n = 0, proto.params - 1 do params[#params + 1] = "p" .. n .. "_" .. (depth + 1) end
 if proto.vararg then params[#params + 1] = "..." end
 local body, ok = decompile(protos, child, names, depth + 1)
 if not ok then complete = false end
 local fn = "function(" .. table.concat(params, ", ") .. ")\n" .. body .. "\nend"
 if #copies > 0 then
 fn = "(function(" .. table.concat(copies, ", ") .. ")\nreturn " .. fn
 .. "\nend)(" .. table.concat(values, ", ") .. ")"
 end
 emit(reg(i.a) .. " = " .. fn)
 return pc
 end

 local function plain(i)
 local op, a, b, c, d, aux = i.op, i.a, i.b, i.c, i.d, i.aux
 local base = op:match("^(%u+)K$")
 if op == "LOADNIL" then emit(reg(a) .. " = nil")
 elseif op == "LOADB" and c == 0 then emit(reg(a) .. " = " .. tostring(b ~= 0))
 elseif op == "LOADN" then emit(reg(a) .. " = " .. d)
 elseif op == "LOADK" or op == "DUPTABLE" then emit(reg(a) .. " = " .. const(d))
 elseif op == "LOADKX" then emit(reg(a) .. " = " .. const(aux))
 elseif op == "MOVE" then emit(reg(a) .. " = " .. reg(b))
 elseif op == "GETGLOBAL" then emit(reg(a) .. " = " .. p.k[aux].value)
 elseif op == "SETGLOBAL" then emit(p.k[aux].value .. " = " .. reg(a))
 elseif op == "GETUPVAL" then emit(reg(a) .. " = " .. up(b))
 elseif op == "SETUPVAL" then emit(up(b) .. " = " .. reg(a))
 elseif op == "GETIMPORT" then
 local names = p.k[d].names
 local expr = names[1]
 for n = 2, #names do expr = index(expr, names[n]) end
 emit(reg(a) .. " = " .. expr)
 elseif op == "GETTABLE" then emit(reg(a) .. " = " .. reg(b) .. "[" .. reg(c) .. "]")
 elseif op == "SETTABLE" then emit(reg(b) .. "[" .. reg(c) .. "] = " .. reg(a))
 elseif op == "GETTABLEKS" then emit(reg(a) .. " = " .. index(reg(b), p.k[aux].value))
 elseif op == "SETTABLEKS" then emit(index(reg(b), p.k[aux].value) .. " = " .. reg(a))
 elseif op == "GETTABLEN" then emit(reg(a) .. " = " .. reg(b) .. "[" .. (c + 1) .. "]")
 elseif op == "SETTABLEN" then emit(reg(b) .. "[" .. (c + 1) .. "] = " .. reg(a))
 elseif op == "NAMECALL" then
 local name = p.k[aux].value
 if isName(name) then methods[a] = { obj = reg(b), name = name }
 else
 emit(reg(a + 1) .. " = " .. reg(b))
 emit(reg(a) .. " = " .. index(reg(a + 1), name))
 end
 elseif BINARY[op] then emit(reg(a) .. " = " .. reg(b) .. " " .. BINARY[op] .. " " .. reg(c))
 elseif base and BINARY[base] then
 emit(reg(a) .. " = " .. reg(b) .. " " .. BINARY[base] .. " " .. const(c))
 elseif op == "SUBRK" or op == "DIVRK" then
 emit(reg(a) .. " = " .. const(b) .. (op == "SUBRK" and " - " or " / ") .. reg(c))
 elseif op == "NOT" then emit(reg(a) .. " = not " .. reg(b))
 elseif op == "MINUS" then emit(reg(a) .. " = -" .. reg(b))
 elseif op == "LENGTH" then emit(reg(a) .. " = #" .. reg(b))
 elseif op == "CONCAT" then emit(reg(a) .. " = " .. table.concat(list(b, c), " .. "))
 elseif op == "NEWTABLE" then emit(reg(a) .. " = {}")
 elseif op == "SETLIST" then
 if c == 0 then
 emit("do local m = table.pack(" .. toTop(b) .. ") table.move(m, 1, m.n, "
 .. aux .. ", " .. reg(a) .. ") end")
 else
 for n = 0, c - 2 do emit(reg(a) .. "[" .. (aux + n) .. "] = " .. reg(b + n)) end
 end
 elseif op == "GETVARARGS" then
 if b == 0 then open = { reg = a, expr = "..." }
 else emit(table.concat(list(a, a + b - 2), ", ") .. " = ...") end
 elseif op == "CALL" then
 local m = methods[a]
 methods[a] = nil
 local first = m and a + 2 or a + 1
 local args = b == 0 and toTop(first) or table.concat(list(first, a + b - 1), ", ")
 local call = (m and (m.obj .. ":" .. m.name) or reg(a)) .. "(" .. args .. ")"
 if c == 0 then open = { reg = a, expr = call }
 elseif c == 1 then emit(call)
 else emit(table.concat(list(a, a + c - 2), ", ") .. " = " .. call) end
 elseif op == "RETURN" then
 local values = b == 0 and toTop(a) or table.concat(list(a, a + b - 2), ", ")
 if values ~= "" then emit("do return " .. values .. " end")
 elseif i.pc + 1 < size then emit("do return end") end
 elseif op == "CLOSEUPVALS" then
 local inLoop = false
 for start, stop in pairs(loops) do
 if i.pc >= start and i.pc <= stop then inLoop = true end
 end
 for q, j in pairs(code) do
 if j.op:match("^FOR.*PREP") and i.pc > q and i.pc < j.target then inLoop = true end
 end
 if inLoop then fail("per-iteration upvalue in loop") end
 for n = a, p.stack - 1 do
 local old = reg(n)
 generation[n] = (generation[n] or 0) + 1
 extra[#extra + 1] = reg(n)
 emit(reg(n) .. " = " .. old)
 end
 elseif not SKIP[op] then fail(op .. " at pc " .. pc) end
 end

 local block
 local function nested(first, last, loop, skip)
 indent = indent + 1
 block(first, last, loop, skip)
 indent = indent - 1
 end

 function block(pc, last, loop, skip)
 while pc < last do
 local i = code[pc]
 i.pc = pc
 local nextpc = pc + i.len
 local back = loops[pc]
 if back and pc ~= skip then 
 local exit = back + code[back].len
 local tail
 for q, j in pairs(code) do
 if q > pc and q < back and q + j.len == back and CONDITIONAL[j.op] and j.target == exit then
 tail = q
 end
 end
 if CONDITIONAL[i.op] and i.target == exit then
 local _, stay = condition(i)
 emit("while " .. stay .. " do")
 nested(nextpc, back, { brk = exit, cont = pc })
 emit("end")
 elseif tail then
 emit("repeat")
 nested(pc, tail, { brk = exit, cont = tail }, pc)
 emit("until " .. (condition(code[tail])))
 else
 emit("while true do")
 nested(pc, back, { brk = exit, cont = pc }, pc)
 emit("end")
 end
 nextpc = exit
 elseif i.op == "NEWCLOSURE" or i.op == "DUPCLOSURE" then
 nextpc = closure(i)
 elseif i.op == "FORNPREP" then
 local a = i.a
 emit("for i" .. pc .. " = " .. reg(a + 2) .. ", " .. reg(a) .. ", " .. reg(a + 1) .. " do")
 emit(" " .. reg(a + 2) .. " = i" .. pc)
 nested(nextpc, i.target - 1, { brk = i.target, cont = i.target - 1 })
 emit("end")
 nextpc = i.target
 elseif i.op:match("^FORGPREP") then
 local a, stop = i.a, i.target
 local names, sets = {}, {}
 for n = 1, bit32.band(code[stop].aux, 255) do
 names[n] = "k" .. pc .. "_" .. n
 sets[n] = reg(a + 2 + n)
 end
 emit("for " .. table.concat(names, ", ") .. " in " .. table.concat(list(a, a + 2), ", ") .. " do")
 emit(" " .. table.concat(sets, ", ") .. " = " .. table.concat(names, ", "))
 nested(nextpc, stop, { brk = stop + 2, cont = stop })
 emit("end")
 nextpc = stop + 2
 elseif i.op == "LOADB" and i.c > 0 then
 emit(reg(i.a) .. " = " .. tostring(i.b ~= 0))
 nextpc = nextpc + i.c
 elseif CONDITIONAL[i.op] then
 local taken, stay = condition(i)
 local n1, n2 = code[nextpc], code[nextpc + 1]
 local t = i.target
 if n1 and n1.op == "LOADB" and n1.c == 1 and n2 and n2.op == "LOADB" and t == nextpc + 1 then
 emit(reg(n1.a) .. " = not not (" .. taken .. ")")
 nextpc = nextpc + 2
 elseif loop and t == loop.brk then emit("if " .. taken .. " then break end")
 elseif loop and t == loop.cont then emit("if " .. taken .. " then continue end")
 elseif t >= nextpc and t <= last then
 local q, prev = nextpc, nil
 while q < t do prev = q; q = q + code[q].len end
 local j = prev and code[prev]
 local hasElse = j and j.op == "JUMP" and j.target > t and j.target <= last
 and not (loop and (j.target == loop.brk or j.target == loop.cont))
 emit("if " .. stay .. " then")
 nested(nextpc, hasElse and prev or t, loop)
 if hasElse then
 emit("else")
 nested(t, j.target, loop)
 end
 emit("end")
 nextpc = hasElse and j.target or t
 else fail("jump shape at pc " .. pc) end
 elseif i.target then
 if loop and i.target == loop.brk then emit("do break end")
 elseif loop and i.target == loop.cont then emit("do continue end")
 elseif i.target ~= nextpc then fail("jump at pc " .. pc) end
 else plain(i) end
 pc = nextpc
 end
 end

 block(0, size)
 generation = {}
 local locals = list(p.params, p.stack - 1)
 local text = table.concat(out, "\n")
 for _, name in ipairs(extra) do
 if text:find("%f[%w_]" .. name .. "%f[^%w_]") then locals[#locals + 1] = name end
 end
 if #locals > 0 then table.insert(out, 1, "local " .. table.concat(locals, ", ")) end
 if not complete then table.insert(out, 1, "-- WARNING: incomplete, NOT equivalent to the original") end
 return table.concat(out, "\n"), complete
end

---------------------------------------------------------------- GUI & SCANNING LOGIC

local parent = gethui and gethui() or game:GetService("Players").LocalPlayer:WaitForChild("PlayerGui")
local old = parent:FindFirstChild("LuauDecompiler")
if old then old:Destroy() end

local gui = Instance.new("ScreenGui")
gui.Name = "LuauDecompiler"
gui.ResetOnSpawn = false
gui.Parent = parent

local button = Instance.new("TextButton")
button.Size = UDim2.fromOffset(220, 52)
button.Position = UDim2.new(0.5, -110, 0.7, 0)
button.BackgroundColor3 = Color3.fromRGB(88, 101, 242)
button.TextColor3 = Color3.new(1, 1, 1)
button.Font = Enum.Font.GothamBold
button.TextSize = 18
button.Text = "Decompile Client"
button.Parent = gui
Instance.new("UICorner", button).CornerRadius = UDim.new(0, 12)

local busy = false

local SERVICES_TO_SCAN = {
 game.Workspace,
 game.StarterPlayer,
}

local function shouldExclude(instance)
 local sss = game:FindFirstChild("ServerScriptService")
 local ss = game:FindFirstChild("ServerStorage")
 if sss and instance:IsDescendantOf(sss) then return true end
 if ss and instance:IsDescendantOf(ss) then return true end
 return false
end

local function scanAndDecompile()
 if busy then return end
 busy = true
 button.Text = "Scanning..."
 
 local results = {}
 
 local function processInstance(inst)
 	-- FIX: Check if SourceBytecode exists before accessing it
	if inst:IsA("LuaSourceContainer") or inst:IsA("ModuleScript") then
		local bc = inst.SourceBytecode
		if bc and #bc > 0 then
			local ok, res = pcall(function()
				local protos, mainId = parse(bc)
				return decompile(protos, mainId, {}, 0)
			end)
			if ok then
				results[inst:GetFullName()] = res[1]
			else
				results[inst:GetFullName()] = "-- Error: " .. tostring(res)
			end
		end
	end
 
 	for _, child in ipairs(inst:GetChildren()) do
 		if not shouldExclude(child) then
 			processInstance(child)
 		end
 	end
 end

 for _, svcName in ipairs({"Workspace", "StarterPlayer"}) do
 	local svc = game:FindFirstChild(svcName)
 	if svc then
 		processInstance(svc)
 	end
 end

 local spScripts = game:GetService("StarterPlayer"):FindFirstChild("StarterPlayerScripts")
 if spScripts then
 	processInstance(spScripts)
 end
 local spCharScripts = game:GetService("StarterPlayer"):FindFirstChild("StarterCharacterScripts")
 if spCharScripts then
 	processInstance(spCharScripts)
 end

 print("=== Decompile Results ===")
 for name, src in pairs(results) do
 	print("--- " .. name .. " ---")
 	print(src)
 	print("\n")
 end
 
 busy = false
 button.Text = "Decompile Client"
 print("Done. Scanned " .. #results .. " files.")
end

button.MouseButton1Click:Connect(scanAndDecompile)
