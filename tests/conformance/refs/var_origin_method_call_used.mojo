@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def m(self, var a: List[Int]) -> ref [a] List[Int]:
        return a


def main():
    var s = S(1)
    var xs: List[Int] = [1, 2]
    print(len(s.m(xs^)))
