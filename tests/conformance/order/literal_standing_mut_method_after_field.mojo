@fieldwise_init
struct S(Movable):
    var v: Int
    var w: Int
    def inc(mut self) -> Int:
        self.w += 1
        return self.w
    def __del__(deinit self):
        print("del S", self.v)

def main():
    var s = S(10, 20)
    var q: List[List[Int]] = [[s.v], [s.inc()]]
    print(q)
