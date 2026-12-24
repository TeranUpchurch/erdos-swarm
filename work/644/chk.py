import importlib, os
for m in ["scipy", "highspy", "numpy", "ortools", "numba", "pysat"]:
    try:
        x = importlib.import_module(m); print(m, getattr(x, "__version__", "?"))
    except Exception as e: print(m, "NO", e)
print(os.cpu_count())
