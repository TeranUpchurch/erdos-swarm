import importlib, os, pickle
for m in ['numpy', 'scipy', 'ortools', 'pysat', 'highspy', 'gurobipy', 'cdd', 'sympy', 'z3', 'gmpy2']:
    try:
        x = importlib.import_module(m); print(m, getattr(x, '__version__', '?'))
    except Exception as e: print(m, 'NO')
print(os.cpu_count())
L = pickle.load(open('cert7_lib.pkl', 'rb')); print(len(L)); print(L[0]); print(L[1])
try:
    import ctypes
    class M(ctypes.Structure):
        _fields_ = [('l', ctypes.c_ulong), ('load', ctypes.c_ulong)]+[(c, ctypes.c_ulonglong) for c in 'abcdefg']
    s = M(); s.l = ctypes.sizeof(M); ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(s)); print('free GB', s.b/2**30, 'total', s.a/2**30)
except Exception as e: print(e)
