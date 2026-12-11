@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def m(self, a: List[Int]) -> ref [a] None:
        pass


def main():
    print(1)
