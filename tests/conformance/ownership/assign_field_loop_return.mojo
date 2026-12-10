@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct W(Movable):
    var a: C
    var b: C

def m3(n: Int):
    var w = W(C(1), C(2))
    var i = 0
    while i < n:
        w.a = C(10 + i)
        if i == 1:
            return
        i += 1


def main():
    m3(3)
