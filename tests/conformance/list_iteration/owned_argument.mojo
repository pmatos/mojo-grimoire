@fieldwise_init
struct P(Copyable, Movable):
    var x: Int

    def __deinit__(deinit self):
        print("drop", self.x)


def sink(var v: P): print(v.x)

def main():
    var xs: List[P] = [P(1), P(2)]
    for x in xs^:
        sink(x^)
    print(100)
