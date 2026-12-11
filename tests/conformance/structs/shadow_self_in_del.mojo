@fieldwise_init
struct S(Movable):
    var v: Int

    def __del__(deinit self):
        if True:
            var self = 1
            print("del-in", self)
        print("del-out", self.v)


def main():
    var s = S(4)
    print("made", s.v)
