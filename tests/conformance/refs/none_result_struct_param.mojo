@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

def f(a: S) -> ref [a] None:
    pass


def main():
    print(1)
