def g(x: S, var z: Int):
    z += x
    _ = z

struct S(ImplicitlyCopyable):
    var f0: Array[S, 2]

def main():
    print(1)
