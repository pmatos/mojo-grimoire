struct D(Movable):
    var v: Int
    def __init__(out self, v: Int):
        self.v = v
    def __deinit__(deinit self):
        print("del D", self.v)

def f(d: D) raises:
    print("f", d.v)
    raise Error("x")

def run() raises:
    f(D(1))

def main():
    try:
        run()
    except e:
        print("caught", e)
