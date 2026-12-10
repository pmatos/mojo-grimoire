@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __neg__() -> Int:
        return 1

def f(a: Int) -> ref [a] Int:
    return a

def main():
    print(f(1))
