@fieldwise_init
struct S(Movable):
    var v: Int

    def show(self, c: Bool):
        var y = self.v
        if c:
            var y = self.v * 10
            print("in", y)
        print("out", y)


def main():
    var s = S(4)
    s.show(True)
