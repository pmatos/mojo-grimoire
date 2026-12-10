@fieldwise_init
struct S(Movable):
    var x: Int
    def __del__(deinit self):
        print("del", self.x)

def main():
    var xs: List[List[S]] = []
    var a: List[S] = [S(1), S(2)]
    var b: List[S] = [S(3)]
    xs.insert(0, a^)
    xs.insert(0, b^)
    print("clear")
    xs.clear()
    print("end")
