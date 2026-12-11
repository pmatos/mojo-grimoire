@fieldwise_init
struct S(Copyable, Movable):
    var x: Int
def f(out r: S):
    r = S(1)
def f(out q: S):
    q = S(2)
def main():
    var s = f()
    print(s.x)
