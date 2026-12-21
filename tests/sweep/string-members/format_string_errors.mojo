def run(t: String) raises:
    print(t.format(1))

def main():
    var ts: List[String] = [String("{}{0}"), String("{2}"), String("{"), String("}"), String("{x}"), String("{:5}"), String("{!r}"), String("{!q}"), String("{0!r}"), String("{} {}")]
    for t in ts:
        try:
            run(t)
        except e:
            print("caught", e)
