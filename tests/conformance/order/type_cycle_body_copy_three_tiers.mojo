def k(var a: S, var n: N, b: Int):
    pass

def g(x: S, n: N):
    k(x, n, True)

struct N(Movable):
    var x: Int

struct S(ImplicitlyCopyable):
    var f0: Array[S, 2]

def main():
    print(1)
