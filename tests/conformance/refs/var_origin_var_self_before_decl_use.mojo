def main():
    var s = S([1, 2])
    ref r = s^.take()
    s = S([3, 4, 5])
    print(len(r))


@fieldwise_init
struct S(Movable):
    var x: List[Int]

    def take(var self) -> ref [self] List[Int]:
        return self.x
