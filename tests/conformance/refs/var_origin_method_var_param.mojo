@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def m(self, var a: List[Int]) -> ref [a] List[Int]:
        return a


def main():
    print(1)
