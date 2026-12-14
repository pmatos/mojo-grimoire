@fieldwise_init
struct Limit(Movable):
    var stop: Int

    def __del__(deinit self):
        print("drop", self.stop)


def select(ref bounds: Limit) -> ref[bounds] Limit:
    print("select")
    return bounds


def main():
    var bounds = Limit(3)
    for i in range(select(bounds).stop): print(i)
    print("done")
