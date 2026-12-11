@fieldwise_init
struct S(Movable):
    var v: Int
    var w: Int

    def __del__(deinit self):
        print("del", self.v)

    def done(deinit self):
        var t = self.w
        if True:
            var t = self.v
            print("done-in", t)
        print("done-out", t)


def main():
    var s = S(4, 8)
    s^.done()
    print("end")
