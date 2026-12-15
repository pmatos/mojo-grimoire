def g(x: S):
    var y: Int = x
    _ = y

struct S(ImplicitlyCopyable):
    var f0: Array[S, 2]

def main():
    print(1)
