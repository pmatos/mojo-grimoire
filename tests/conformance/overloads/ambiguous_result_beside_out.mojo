@fieldwise_init
struct S(Copyable, Movable):
    var x: Int
def f() -> S:
    return S(1)
def f(out r: S):
    r = S(2)
def main():
    var s = f()
    print(s.x)
