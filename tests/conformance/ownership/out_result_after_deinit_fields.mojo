@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)

struct P(Movable):
    var a: C
    var b: C

    def __init__(out self):
        self.a = C(1)
        self.b = C(2)

    def consume(deinit self, out r: C):
        print("in")
        r = C(3)

def main():
    var p = P()
    var r = p^.consume()
    print(r.id)
