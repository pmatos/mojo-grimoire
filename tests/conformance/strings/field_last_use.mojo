@fieldwise_init
struct Readout(Movable):
    var text: String

    def __getitem__(mut self, i: Int) -> String:
        print("get", self.text, i)
        self.text += String(9)
        return self.text + String(i)

    def __setitem__(mut self, i: Int, v: String):
        self.text = v

    def __deinit__(deinit self):
        print("end", self.text)

@fieldwise_init
struct Snapshot(Movable):
    var before: String
    var first: String
    var between: String
    var second: String

def main():
    var a = Readout(String(12))
    var b = Readout(String(34))
    var p = Snapshot(a.text, b[1], a.text, b[2])
    print("values", p.before, p.first, p.between, p.second)
