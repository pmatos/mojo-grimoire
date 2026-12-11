@fieldwise_init
struct S(Movable):
    var v: Int

    def __del__(deinit self):
        var x = self.v
        if x > 0:
            var x = x * 2
            print("del-in", x)
        print("del-out", x)


def main():
    var s = S(4)
    print("made", s.v)
