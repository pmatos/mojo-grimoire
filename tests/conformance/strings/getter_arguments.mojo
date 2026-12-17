@fieldwise_init
struct Readout(Movable):
    var until: String

    def __getitem__(self, i: Int) -> String:
        print(i, self.until)
        return self.until

def change(mut box: Readout) -> Int:
    box.until += String(9)
    return 3

def main():
    var r = Readout(String(12))
    print(String(r[0], change(r), r[1]))
