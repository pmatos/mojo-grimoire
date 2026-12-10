@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def other(a: List[Int]) -> ref [a] None:
        pass


def main():
    print(1)
