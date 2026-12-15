@fieldwise_init
struct T(Movable):
    var v: Int
    var w: Int
    def __del__(deinit self):
        print("del", self.v)

def show(v: Int) -> Int:
    print("show", v)
    return v

def main():
    var t = T(9, 8)
    var q: List[Int] = [[t.v], show(t.w)]
    print(q)
