struct W(Movable):
    var s: S

def g(w: W):
    var y = w.s
    _ = y^

def h():
    var b: Bool = 6
    print(b)

struct S(ImplicitlyCopyable):
    var f0: Array[S, 2]

def main():
    print(1)
