from e195_ho import ho_prefix, safe
P = ho_prefix(10)
bad = [i for i in range(len(P)+1) if not safe(P[:i], False)[0]]
print(len(P), "unsafe prefix lengths:", bad[:20], "count", len(bad))
