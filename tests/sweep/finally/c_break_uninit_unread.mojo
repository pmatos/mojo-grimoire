def main():
    for i in range(2):
        var x: Int
        try:
            if i == 0:
                continue
            x = 2
        finally:
            print("fin")
        print("read", x)
    print("end")
