struct D:
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del", self.n)

def main():
    var i = 0
    while i < 4:
        i += 1
        var d = D(i)
        if i == 2:
            continue
        if i == 3:
            print("break at", d.n)
            break
        print("end", d.n)
    print("after", i)
