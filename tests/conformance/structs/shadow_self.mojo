@fieldwise_init
struct S(Movable):
    var v: Int

    def show(self, c: Bool):
        if c:
            var self = 3
            print("in", self)
        print("out", self.v)


def main():
    var s = S(4)
    s.show(True)
