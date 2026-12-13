@fieldwise_init
struct Pt(Movable):
    var x: Int
    var y: Int


@fieldwise_init
struct Keep(Movable):
    var a: Pt
    var b: Pt

    def __deinit__(deinit self):
        var k = self.a^
        self.a.x = 1
        self.a.y = 2
        print(k.x, self.a.x)


def main():
    var k = Keep(Pt(5, 6), Pt(7, 8))
    print(k.b.y)
