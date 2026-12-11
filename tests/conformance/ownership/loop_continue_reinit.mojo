struct D:
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del", self.n)

def take(var d: D):
    print("take", d.n)

def main():
    var x = D(1)
    var i = 0
    while i < 3:
        i += 1
        if i == 2:
            take(x^)
            x = D(5)
            continue
        print("body", x.n)
    print("after", x.n)
