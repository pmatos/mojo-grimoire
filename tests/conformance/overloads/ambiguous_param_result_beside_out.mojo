@fieldwise_init
struct S(Copyable, Movable):
    var x: Int
def f(x: Int) -> S:
    return S(x)
def f(x: Int, out r: S):
    r = S(x)
def main():
    var s = f(1)
    print(s.x)
