@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)

def main():
    var x = W(3)
    try:
        print("body", x.n)
        print("after")
    except:
        print(x.n)
    print("end")
