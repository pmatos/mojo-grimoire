struct D:
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del", self.n)

def take(var d: D):
    print("take", d.n)

def main():
    var i = 0
    while i < 3:
        i += 1
        var a = D(10 + i)
        var b = D(20 + i)
        if i == 1:
            print("cont", b.n)
            continue
        if i == 2:
            print("brk", a.n)
            break
        print("tail", a.n, b.n)
    print("after", i)
