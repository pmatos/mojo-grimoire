def main():
    var x = 1
    var i = 0
    while i < 1:
        var x = 2
        if x == 2:
            var x = 3
            print("deep", x)
        print("in", x)
        i += 1
    print("out", x)
