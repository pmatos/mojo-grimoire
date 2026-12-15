def g(x: S, mut y: S):
    y = x

def h():
    var b: Bool = 6
    print(b)

struct S(ImplicitlyCopyable):
    var f0: Array[S, 2]

def main():
    print(1)
