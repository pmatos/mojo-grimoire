@fieldwise_init
struct S(ImplicitlyCopyable):
    var x: Int

    def m(self, var a: List[Int]) -> ref [a] List[Int]:
        return a


def main():
    var x = S(1)
    ref r = x.m([1])
    print(x.x)
