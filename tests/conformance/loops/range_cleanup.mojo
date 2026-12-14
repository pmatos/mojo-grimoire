@fieldwise_init
struct Token(Movable):
    var n: Int

    def __del__(deinit self):
        print("drop", self.n)


def main():
    var header = Token(5)
    var live = Token(10)
    for i in range(header.n):
        var item = Token(i)
        if i == 0:
            continue
        if i == 2:
            break
        print(live.n, item.n)
    print("after")
