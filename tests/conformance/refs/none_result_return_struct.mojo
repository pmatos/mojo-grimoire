@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

def f(a: S) -> ref [a] None:
    return a


def main():
    print(1)
