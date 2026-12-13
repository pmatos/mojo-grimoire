@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print(self.id)


def main():
    var i = 0
    var x: C
    while i < 3:
        if i < 3:
            while i < 3:
                i += 1
                x = C(i)
                print("value", x.id)
                if i < 2:
                    continue
                break
        continue
    print("end")
