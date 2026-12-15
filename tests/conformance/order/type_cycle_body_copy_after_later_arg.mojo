def k(var a: S, b: Int):
    pass

def g(x: S):
    k(x, True)

struct S(ImplicitlyCopyable):
    var f0: Array[S, 2]

def main():
    print(1)
