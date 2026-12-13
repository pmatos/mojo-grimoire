@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print(self.id)


def main():
    var i = 0
    var x: C
    while i < 0:
        while i < 0:
            x = C(i)
            break
        continue
    print(x.id)
