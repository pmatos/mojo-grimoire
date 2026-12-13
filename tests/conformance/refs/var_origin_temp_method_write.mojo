@fieldwise_init
struct S(ImplicitlyCopyable):
    var i: Int

    def get(ref self, var y: List[Int]) -> ref [self, y] List[Int]:
        return y


def main():
    var x = S(1)
    ref r = x.get([1])
    r.append(3)
