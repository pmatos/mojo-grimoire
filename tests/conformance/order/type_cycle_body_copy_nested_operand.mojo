def fi(var s: S) -> S:
    return s^

def g(x: S, z: Int):
    _ = z + fi(x)

struct S(ImplicitlyCopyable):
    var f0: Array[S, 2]

def main():
    print(1)
