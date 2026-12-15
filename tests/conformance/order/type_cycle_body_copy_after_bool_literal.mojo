def k(var a: S, b: Bool):
    pass

def g(x: S):
    k(x, 6)

struct S(ImplicitlyCopyable):
    var f0: Array[S, 2]

def main():
    print(1)
