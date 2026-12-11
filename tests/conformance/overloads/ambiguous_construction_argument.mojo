@fieldwise_init
struct S(Copyable, Movable):
    var x: Int
def f(x: Int) -> Int:
    return 1
def f(var x: Int) -> Int:
    return 2
def main():
    var a = 1
    var s = S(f(a + 1))
    print(s.x)
