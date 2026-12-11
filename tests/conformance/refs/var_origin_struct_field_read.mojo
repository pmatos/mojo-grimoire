@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

def f(var a: S) -> ref [a] Int:
    return a.x


def main():
    print(1)
