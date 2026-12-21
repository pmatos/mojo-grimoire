@fieldwise_init
struct P(Copyable, Writable):
    var x: Int

    def write_to(self, mut w: Some[Writer]):
        w.write("P", self.x)

def main():
    print("{}|{!r}".format(P(1), P(2)))
