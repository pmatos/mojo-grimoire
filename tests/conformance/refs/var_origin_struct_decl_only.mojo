@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

def f(var a: S) -> ref [a] S:
    return a


def main():
    print(1)
