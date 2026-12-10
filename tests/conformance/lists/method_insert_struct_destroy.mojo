@fieldwise_init
struct S(Movable):
    var x: Int

    def __del__(deinit self):
        print("del", self.x)

def main():
    var xs: List[S] = [S(1), S(2)]
    xs.insert(1, S(3))
    var s = S(4)
    xs.insert(0, s^)
    print("after", len(xs), xs[0].x, xs[2].x)
