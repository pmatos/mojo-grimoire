@fieldwise_init
struct S(Movable):
    var x: Int

    def __del__(deinit self):
        print("del", self.x)

def main():
    var xs: List[S] = [S(1), S(2), S(3)]
    print("a")
    xs.clear()
    print("b")
    xs.insert(0, S(5))
    print("c", xs.__len__())
