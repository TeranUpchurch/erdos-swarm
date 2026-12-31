exec(open('ah.py').read().split('for swap')[0])
M=[sum(1<<x for x in e) for e in build(False)]
def good(k,m): return any((e&-e)==(1<<k) and (m&e==e or m&e==0) for e in M)
CUT=11
chunks=[]
def term(k,m):
    if good(k,m): return f"(go_prune {k} {m} (by decide +kernel))" if k>0 else None
    if k==CUT:
        chunks.append(m); return f"go_chunk_{m}"
    j=k-1
    a=term(j,m); b=term(j,m|(1<<j))
    return f"(go_node {j} {m} {m|(1<<j)} rfl\n  {a}\n  {b})"
root=term(17,0)
p='C:/Users/teran/erdos-swarm-901-lean/work/901/Erdos901_m5_le_51.lean'
s=open(p,encoding='utf-8').read()
a=s.index('set_option profiler true in')
b=s.index('/-- The bitmask of the set')
new='''theorem go_prune (k m : ℕ) (h : good k m = true) : go k m = true := by
  cases k with
  | zero => exact h
  | succ k => rw [go, h, Bool.true_or]

theorem go_node (k m m' : ℕ) (e : m ||| (1 <<< k) = m') (h₀ : go k m = true)
    (h₁ : go k m' = true) : go (k + 1) m = true := by
  rw [go, e, h₀, h₁, Bool.and_self, Bool.or_true]

/-! The search tree is cut at depth `%d` into separate declarations, which keeps
the memory used by the kernel small. -/

''' % CUT
for c in chunks:
    new+=f"set_option maxRecDepth 100000 in\ntheorem go_chunk_{c} : go {CUT} {c} = true := by decide +kernel\n\n"
new+=f"/-- All `2 ^ 17` colourings have a monochromatic edge. -/\ntheorem go_ok : go 17 0 = true :=\n  {root}\n\n"
s=s[:a]+new+s[b:]
open(p,'w',encoding='utf-8',newline='\n').write(s)
print(len(chunks),root.count('go_prune'))
