@fieldwise_init
struct S(Movable):
    var x: Int

def f(s: S) -> ref [s] Int:
    return s.x()

def main():
    var s = S(1)
    print(f(s))
