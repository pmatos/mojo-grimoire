@fieldwise_init
struct In(Writable):
    var n: Int

    def write_to(self, mut w: Some[Writer]):
        w.write("In", self.n)


@fieldwise_init
struct Out(Writable):
    var a: In
    var b: Bool

    def write_to(self, mut w: Some[Writer]):
        w.write("<", self.a, ",", self.b, ">")


def main():
    print(Out(In(3), True))
