@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def bad() raises -> Int:
    print("raise")
    raise Error("e")


def main():
    for i in range(2):
        var a = W(i)
        try:
            _ = bad()
        except:
            continue
        finally:
            print("fin")
            use(a)
    print("end")
